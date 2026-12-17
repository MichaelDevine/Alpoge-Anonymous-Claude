import Proofs.WittVector.WittDerivationMvpolyDefs
import Proofs.WittVector.WittMvpolyMatrix15

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs4026
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

private def aux_sym_8490 (K S : Type) [Field K] [CommRing S] [Algebra K S] (n : ℤ) (U : ℕ) :
    Submodule K S :=
  if 0 ≤ n + (U : ℤ) then ⊤ else ⊥

section h_step_25690
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]

private theorem aux_lem_17083 (p m : ℕ) (μ : Type) :
    SubmoduleStruct3 (auxDef_10656 (μ := μ) p m (aux_sym_8490 K S)) := by
  apply of_submodule_lem_21
  · intro U a b hab
    unfold aux_sym_8490
    by_cases h : 0 ≤ a + (U : ℤ)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · simp [aux_sym_8490]
  · intro a b U U'
    unfold aux_sym_8490
    by_cases h : 0 ≤ a + b + ((U + U' : ℕ) : ℤ)
    · rw [if_pos h]
      exact le_top
    · rw [if_neg h]
      by_cases ha : 0 ≤ a + (U : ℤ)
      · have hb : ¬ 0 ≤ b + (U' : ℤ) := by push_cast at h; omega
        rw [if_neg hb, Submodule.mul_bot]
      · rw [if_neg ha, Submodule.bot_mul]

private theorem aux_mem_lem_1459 {p m : ℕ} {μ : Type} {n : ℤ} (hn : 0 ≤ n)
    (f : AuxStruct4 S fun _ : μ => m + 1) : f ∈ auxDef_10656 p m (aux_sym_8490 K S) n := by
  refine fun d => ?_
  unfold aux_sym_8490
  rw [if_pos (by positivity)]
  exact Submodule.mem_top

private theorem le_of_coeff_lem_5 {p m : ℕ} {μ : Type} {n : ℤ} {f : AuxStruct4 S fun _ : μ => m + 1}
    (hf : f ∈ auxDef_10656 p m (aux_sym_8490 K S) n) {d : aux_sym_87 fun _ : μ => m + 1} (hd : f.coeff d ≠ 0) :
    0 ≤ n + (Finsupp.weight (fun v : aux_sym_384 fun _ : μ => m + 1 => p ^ v.1.2) d : ℤ) := by
  have h := hf d
  unfold aux_sym_8490 at h
  split_ifs at h with h'
  · exact h'
  · exact absurd ((Submodule.mem_bot K).1 h) hd
private theorem aux_mem_lem_650 {p m : ℕ} {μ : Type} (w : aux_sym_384 fun _ : μ => m + 1) {n : ℤ}
    (hn : 0 ≤ n + (p : ℤ) ^ w.1.2) :
    (X w : AuxStruct4 S fun _ : μ => m + 1) ∈ auxDef_10656 p m (aux_sym_8490 K S) n := by
  classical
  refine fun e => ?_
  by_cases he : Finsupp.single w 1 = e
  · subst he
    unfold aux_sym_8490
    rw [if_pos]
    · exact Submodule.mem_top
    · simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using hn
  · rw [MvPolynomial.coeff_X, if_neg he]
    exact zero_mem _
end h_step_25690

private theorem finsupp_sum_mem_of_finset_lem {p m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (A : Finset κ) (I : aux_sym_87 fun _ : κ => m + 1) :
    Finsupp.weight (fun w : aux_sym_384 fun _ : κ => m + 1 =>
        (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2) I =
      (index p m Γ I : ℤ) + ((∑ a ∈ Aᶜ, aux_sym_8248 p I a : ℕ) : ℤ) := by
  simp only [index, aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Aᶜ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq]
  by_cases ha : w.1.1 ∈ A
  · rw [if_pos ha, if_neg (by simpa using ha)]
    push_cast
    ring
  · rw [if_neg ha, if_pos (by simpa using ha)]
    push_cast
    ring

private theorem finsupp_sum_lem_6 {p m : ℕ} {σ ν : Type} [Fintype ν] [DecidableEq σ]
    [DecidableEq ν] {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ) (I' : aux_sym_87 fun _ : σ ⊕ ν => m + 1) :
    Finsupp.weight (fun w : aux_sym_384 fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 *
        ((Sum.elim (fun _ => (Γ : ℤ)) (fun _ => (Γ : ℤ) + 1) : σ ⊕ ν → ℤ) w.1.1 - 2 * w.1.2)) I' =
      (index p m Γ I' : ℤ) + ((∑ i, aux_sym_8248 p I' (Sum.inr i) : ℕ) : ℤ) := by
  simp only [index, aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  obtain ⟨⟨l, j⟩, hj⟩ := w
  cases l with
  | inl s => simp
  | inr i =>
    simp only [Sum.elim_inr, Sum.inr.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast
    ring

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

theorem aux_le_lem_3293 [DecidableEq σ] [DecidableEq ν] (hSub : AuxNs312) {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : aux_sym_87 fun _ : σ ⊕ ν => m + 1)
    (I : aux_sym_87 fun _ : κ => m + 1) (d : aux_sym_87 fun _ : ν × A => m + 1)
    (h : ((ev (AuxStruct4 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (wittMvpolyMatrixDef_15 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    index p m Γ I' + ∑ i, aux_sym_8248 p I' (Sum.inr i) ≤ index p m Γ I + ∑ a ∈ Aᶜ, aux_sym_8248 p I a +
      Finsupp.weight (fun q : aux_sym_384 fun _ : ν × A => m + 1 => p ^ q.1.2) d := by
  let Φ : ℤ → Submodule K (AuxStruct4 S fun _ : ν × A => m + 1) := auxDef_10656 p m (aux_sym_8490 K S)
  have hΦ : SubmoduleStruct3 Φ := aux_lem_17083 p m (ν × A)
  let ω : (aux_sym_384 fun _ : κ => m + 1) → ℤ := fun w =>
    (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2
  let γ : σ ⊕ ν → ℤ := Sum.elim (fun _ => (Γ : ℤ)) fun _ => (Γ : ℤ) + 1
  have hC : ∀ s : WittVector p (AuxStruct4 S fun _ : ν × A => m + 1),
      AuxStruct114 p m Φ ω 0 (WittVector.map (C : _ →+* auxDef_6098 m S ν κ A) s) := fun s =>
    AuxStruct114.aux_lem_390 s fun j _ => aux_mem_lem_1459 (by
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      linarith) _
  have hS : ∀ s : WittVector p S, AuxStruct114 p m Φ ω 0 (WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap S (AuxStruct4 S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hK : ∀ s : WittVector p K, AuxStruct114 p m Φ ω 0 (WittVector.map (algebraMap K (auxDef_6098 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap K (auxDef_6098 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap K (AuxStruct4 S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have h_step_17950 : ∀ a ∈ A, AuxStruct114 p m Φ ω Γ (aux_sym_3790 p (fun _ : κ => m + 1) (AuxStruct4 S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine AuxStruct114.aux_sym_3790 hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_pos ha, add_zero]
  have h_step_34546 : ∀ a ∉ A, AuxStruct114 p m Φ ω (Γ + 1) (aux_sym_3790 p (fun _ : κ => m + 1) (AuxStruct4 S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine AuxStruct114.aux_sym_3790 hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_neg ha]
    exact le_of_eq (by ring)
  have h_step_32912 : ∀ a, AuxStruct114 p m Φ ω Γ (aux_sym_3790 p (fun _ : κ => m + 1) (AuxStruct4 S fun _ : ν × A => m + 1) a) := by
    intro a
    by_cases ha : a ∈ A
    · exact h_step_17950 a ha
    · exact AuxStruct114.mono hΦ (by omega) (h_step_34546 a ha)
  have h_step_42902 : ∀ l, AuxStruct114 p m Φ ω Γ (wittMatrixAlgHomDef_2 v A l) := by
    intro l
    refine AuxStruct114.aux_sym_39 hSub hΦ _ _ fun a _ => ?_
    exact AuxStruct114.mono hΦ (by omega) (AuxStruct114.mul hSub hΦ (hS (v l a)) (h_step_32912 a))
  have hx : ∀ l, AuxStruct114 p m Φ ω 0 (WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) (x l)) := fun l => hS _
  have h_step_37986 : ∀ q, AuxStruct114 p m Φ ω 1 (WittVector.map (C : _ →+* auxDef_6098 m S ν κ A)
      (wittMvpolyMatrixDef_13 (m := m) ρ x v A q)) := by
    intro q
    refine AuxStruct114.aux_lem_390 _ fun j hj => ?_
    have hj' : j < m + 1 := by omega
    simp only [wittMvpolyMatrixDef_13, WittVector.coeff_mk, dif_pos hj']
    refine aux_mem_lem_650 _ ?_
    show (0 : ℤ) ≤ _ + (p : ℤ) ^ j
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    nlinarith
  have h_step_26073 : ∀ l, AuxStruct114 p m Φ ω (γ l) (wittMvpolyMatrixDef_15 ρ x v A l) := by
    rintro (s | i)
    · exact h_step_42902 (.inl s)
    · have hT := (AuxStruct114.aux_decl_174 hSub hΦ (WittVector.map (algebraMap K (auxDef_6098 m S ν κ A)))
        (fun l => WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) (x l)) (wittMatrixAlgHomDef_2 v A) hK hx
        (Int.natCast_nonneg Γ) h_step_42902 (ρ i)).2
      show AuxStruct114 p m Φ ω ((Γ : ℤ) + 1) (_ + _ + _)
      refine (AuxStruct114.add hSub hΦ (AuxStruct114.add hSub hΦ (AuxStruct114.mono hΦ (by omega) hT) ?_).1 ?_).1
      · refine AuxStruct114.aux_sym_39 hSub hΦ _ _ fun a ha => ?_
        have h0 : AuxStruct114 p m Φ ω 0 (∑ l, eval₂ (WittVector.map (algebraMap K (auxDef_6098 m S ν κ A)))
            (fun l => WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) (x l)) (pderiv l (ρ i)) *
              WittVector.map (algebraMap S (auxDef_6098 m S ν κ A)) (v l a)) :=
          AuxStruct114.aux_sym_39 hSub hΦ _ _ fun l _ =>
            AuxStruct114.mono hΦ (by omega) (AuxStruct114.mul hSub hΦ (AuxStruct114.eval hSub hΦ _ _ hK hx _) (hS _))
        exact AuxStruct114.mono hΦ (by omega) (AuxStruct114.mul hSub hΦ h0 (h_step_34546 a (Finset.mem_compl.1 ha)))
      · refine AuxStruct114.aux_sym_39 hSub hΦ _ _ fun a _ => ?_
        exact AuxStruct114.mono hΦ (by omega) (AuxStruct114.mul hSub hΦ (h_step_37986 (i, a)) (h_step_17950 a a.2))
  have hM := AuxStruct114.aux_decl_206 hSub hΦ γ (wittMvpolyMatrixDef_15 ρ x v A) h_step_26073 I' I
  have h0 := le_of_coeff_lem_5 hM h
  rw [finsupp_sum_mem_of_finset_lem hΓ A I, finsupp_sum_lem_6 hΓ I'] at h0
  omega

end aux_sym_5167.AuxNs1036.AuxNs4026
