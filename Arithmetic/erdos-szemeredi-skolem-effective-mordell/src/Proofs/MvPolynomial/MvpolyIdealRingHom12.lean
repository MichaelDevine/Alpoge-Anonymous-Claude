module
public import Proofs.MvPolynomial.MvpolyPolyMatrix65

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs5683

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 aux_sym_5167.aux_sym_6953 Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

private theorem of_mvpoly_lem_333 {σ : Type} {b b' : ℕ} (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : aux_sym_388 b P) :
    aux_sym_388 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem mvpoly_lem_168 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (l : σ) : aux_sym_388 b (X l : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X l).le.trans hb, ?_⟩
  simp [support_X, Nat.one_le_two_pow]

private theorem mvpoly_lem_268 {σ : Type} (b : ℕ) : aux_sym_388 b (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, support_C]
  simp [Nat.one_le_two_pow]

private theorem of_mvpoly_lem_401 {σ : Type} {b b' : ℕ} (N : ℕ) {P : MvPolynomial σ ℤ} (hP : aux_sym_388 b P)
    (hb : b ≤ b') (hN : N * 2 ^ b ≤ 2 ^ b') : aux_sym_388 b' (C (N : ℤ) * P) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hP.1.trans hb), ?_⟩
  calc ∑ a ∈ (C (N : ℤ) * P).support, ((C (N : ℤ) * P).coeff a).natAbs
      = ∑ a ∈ P.support, ((C (N : ℤ) * P).coeff a).natAbs := by
        refine Finset.sum_subset (fun a ha => ?_) (fun a _ ha => ?_)
        · rw [mem_support_iff, coeff_C_mul] at ha
          rw [mem_support_iff]
          exact right_ne_zero_of_mul ha
        · rw [notMem_support_iff.1 ha, Int.natAbs_zero]
    _ = N * ∑ a ∈ P.support, (P.coeff a).natAbs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [coeff_C_mul, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ N * 2 ^ b := Nat.mul_le_mul_left _ hP.2
    _ ≤ 2 ^ b' := hN

private theorem aux_lem_3156 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {b b' : ℕ} (h : b ≤ b')
    (hx : aux_sym_9536 b y x) : aux_sym_9536 b' y x := by
  obtain ⟨H, hH, h_step_53716, h_step_39941⟩ := hx
  exact ⟨H, hH, of_mvpoly_lem_333 h h_step_53716, h_step_39941⟩

private theorem aux_le_lem_1518 (n : ℕ) : n ! ≤ 2 ^ n ^ 2 :=
  calc n ! ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    _ = 2 ^ n ^ 2 := by rw [← pow_mul, sq]

private theorem alg_hom_aeval_eq_of_mvpoly_lem_10 (T : AuxNs4691 g M) (P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 P) = aeval (fun l => aux_sym_2772 T (.inl l)) P := by
  rw [T.alg_hom_eq_of_mvpoly_lem_15]
  refine DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (ringHomDef_65 g).comp T.ρ)
    (g := (aeval (fun l => aux_sym_2772 T (.inl l)) : MvPolynomial _ ℤ →ₐ[ℤ] auxDef_9557 g).toRingHom)
    (fun n => ?_) (fun l => ?_)) P
  · simp
  · show ringHomDef_65 g (T.ρ (X l)) = aeval (fun l => aux_sym_2772 T (.inl l)) (X l)
    rw [aeval_X]
    rfl

theorem mvpoly_ring_hom_ne_zero_of_card_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : auxDef_3832 G) {s : ℕ} (T : AuxNs4691 g M)
    (hs : AuxNs2363 T s) {N : ℕ} (hN : 0 < N) (h_step_38299 : N ∣ (G s)!)
    {F : AuxNs4083 T.cone.auxDef_10237 (auxDef_9557 g) g} (hF : T.aux_decl_738 N F)
    (h_step_40667 : ∀ a, ∃ c, F.coord a = algHomDef_256 M c) (hcard : card F.fld_219 ≤ s) (i : F.Open)
    (c : F.fld_219) :
    ∃ (τ : Type) (_ : Fintype τ) (y : τ → auxDef_9557 g) (hy : AlgebraicIndependent ℚ y) (ι : Type) (_ : Fintype ι)
      (w : ι → auxDef_9557 g) (π : MvPolynomial ι ℤ →+* aux_sym_7565 (aux_decl_45 (auxDef_9557 g) (F.den i)) F.coord c),
      (AuxNs1828.mk (auxDef_9557 g) τ y hy).AuxStruct302 (G (2 * G s ^ 2)) w ∧ Function.Surjective π ∧
      RingHom.ker π = aux_decl_31 w ∧
      ∀ a, ∃ l, (π (X l) : auxDef_9557 g) = F.coord a / F.coord c ∧ w l ≠ 0 := by
  classical
  obtain ⟨τ, _, y, hy, hτ, h_step_8038, hsize⟩ := hs.sized
  have h_step_27887 := hT.1.1.2.1
  have hsG : s < G s := (Nat.lt_pow_self (by omega : 1 < s + 2)).trans_le (hG.2 s) |>.trans_le' (by omega)
  have h_step_47085 : G s ≤ G s ^ 2 := Nat.le_self_pow two_ne_zero _
  have aux_sym_8090 : s ≤ 2 * G s ^ 2 := by omega
  have hb1 : 1 ≤ 2 * G s ^ 2 := by omega
  have hbG : 2 * G s ^ 2 ≤ G (2 * G s ^ 2) :=
    ((Nat.lt_pow_self (by omega : 1 < 2 * G s ^ 2 + 2)).trans_le (hG.2 _)).le.trans' (by omega)
  have hN' : N * 2 ^ s ≤ 2 ^ (2 * G s ^ 2) :=
    calc N * 2 ^ s ≤ 2 ^ G s ^ 2 * 2 ^ s :=
          Nat.mul_le_mul_right _ ((Nat.le_of_dvd (Nat.factorial_pos _) h_step_38299).trans (aux_le_lem_1518 _))
      _ = 2 ^ (G s ^ 2 + s) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * G s ^ 2) := Nat.pow_le_pow_right two_pos (by omega)
  let E : AuxNs1828 := AuxNs1828.mk (auxDef_9557 g) τ y hy
  let u : T.cone.θ ⊕ T.cone.η → auxDef_9557 g := fun l => aux_sym_2772 T (.inl l)
  let A := aux_decl_45 (auxDef_9557 g) (F.den i)
  let w : (T.cone.θ ⊕ T.cone.η) ⊕ Option F.fld_219 → auxDef_9557 g :=
    Sum.elim u fun o => o.elim (algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (F.den i))⁻¹
      fun a => F.coord a / F.coord c
  have hu : ∀ l, aux_sym_9536 (2 * G s ^ 2) y (u l) := fun l => aux_lem_3156 aux_sym_8090 (hsize (.inl l))
  have hfc : ∀ a, aux_sym_9536 (2 * G s ^ 2) y (algHomDef_256 M a) := fun a =>
    aux_lem_3156 aux_sym_8090 (hsize (.inr a))
  have hden : algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (F.den i) ≠ 0 :=
    (map_ne_zero_iff _ T.alg_hom_injective_lem).2 (hF.den_eq i ▸ T.aux_ne_zero_lem_28 hN _)
  have h_step_52907 : aux_sym_9536 (G (2 * G s ^ 2)) y (algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (F.den i))⁻¹ := by
    refine (h_step_27887 E (2 * G s ^ 2) _).1 u _ hu ?_
    refine ⟨1, C (N : ℤ) * T.ch (hF.fld_418 i), mvpoly_lem_268 _,
      of_mvpoly_lem_401 N (hs.aux_sym_4531.2.2.1 _) aux_sym_8090 hN', ?_, ?_⟩
    · rw [← alg_hom_aeval_eq_of_mvpoly_lem_10, ← AuxNs4691.aux_decl_360, ← hF.den_eq]
      exact hden
    · rw [← alg_hom_aeval_eq_of_mvpoly_lem_10, ← AuxNs4691.aux_decl_360, ← hF.den_eq, map_one]
      exact mul_inv_cancel₀ hden
  have h_step_53174 : ∀ a, aux_sym_9536 (G (2 * G s ^ 2)) y (F.coord a / F.coord c) := fun a => by
    obtain ⟨aux_sym_741, hca⟩ := h_step_40667 a
    obtain ⟨cc, hcc⟩ := h_step_40667 c
    refine (h_step_27887 E (2 * G s ^ 2) _).1 (algHomDef_256 M) _ hfc ?_
    refine ⟨X aux_sym_741, X cc, mvpoly_lem_168 hb1 _, mvpoly_lem_168 hb1 _, ?_, ?_⟩
    · rw [aeval_X, ← hcc]
      exact F.aux_sym_9665 c
    · rw [aeval_X, aeval_X, ← hca, ← hcc]
      exact mul_div_cancel₀ _ (F.aux_sym_9665 c)
  have hR : ∀ r : T.cone.auxDef_10237, algebraMap T.cone.auxDef_10237 (auxDef_9557 g) r ∈ aux_sym_7565 A F.coord c := fun r =>
    (aux_sym_7565 A F.coord c).algebraMap_mem (algebraMap T.cone.auxDef_10237 A r)
  have hinv : (algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (F.den i))⁻¹ ∈ aux_sym_7565 A F.coord c :=
    (aux_sym_7565 A F.coord c).algebraMap_mem (⟨_, Algebra.subset_adjoin rfl⟩ : A)
  have hw : ∀ l, w l ∈ aux_sym_7565 A F.coord c := by
    rintro (l | _ | a)
    · exact hR (T.cone.aux_sym_4193 (X l))
    · exact hinv
    · exact Algebra.subset_adjoin ⟨a, rfl⟩
  have hmem : ∀ p : MvPolynomial _ ℤ, aeval w p ∈ aux_sym_7565 A F.coord c := fun p => by
    induction p using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p l hp => simpa using mul_mem hp (hw l)
  have h_step_42525 : ∀ r : T.cone.auxDef_10237, algebraMap T.cone.auxDef_10237 (auxDef_9557 g) r ∈
      (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] auxDef_9557 g).range := fun r => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (AlgHom.mem_range _).2 ⟨rename Sum.inl P, by rw [aeval_rename]; exact (alg_hom_aeval_eq_of_mvpoly_lem_10 T P).symm⟩
  have hA : ∀ x : A, (x : auxDef_9557 g) ∈ (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] auxDef_9557 g).range := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      exact (AlgHom.mem_range _).2 ⟨X (.inr none), by rw [aeval_X]; exact hx.symm⟩
    | algebraMap r => exact h_step_42525 r
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  have hsurj : ∀ x ∈ aux_sym_7565 A F.coord c, x ∈ (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] auxDef_9557 g).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact (AlgHom.mem_range _).2 ⟨X (.inr (some a)), by rw [aeval_X]; rfl⟩
    | algebraMap a => exact hA a
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  refine ⟨τ, inferInstance, y, hy, _, inferInstance, w,
    (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] auxDef_9557 g).toRingHom.codRestrict (aux_sym_7565 A F.coord c) hmem,
    ⟨hτ.trans (hsG.le.trans (hG.1 aux_sym_8090)), ?_, ?_⟩, ?_, ?_, fun a => ⟨.inr (some a), ?_, ?_⟩⟩
  · have h_step_219 : card (T.cone.θ ⊕ T.cone.η) ≤ s := by
      refine le_trans ?_ h_step_8038
      rw [card_sum (α := T.cone.θ ⊕ T.cone.η)]
      exact Nat.le_add_right _ _
    rw [card_sum, card_option]
    omega
  · rintro (l | _ | a)
    · exact aux_lem_3156 (hsG.le.trans (hG.1 aux_sym_8090)) (hsize (.inl l))
    · exact h_step_52907
    · exact h_step_53174 a
  · rintro ⟨x, hx⟩
    obtain ⟨p, hp⟩ := hsurj x hx
    exact ⟨p, Subtype.ext hp⟩
  · ext p
    rw [RingHom.mem_ker, RingHom.mem_ker, ← Subtype.coe_inj]
    rfl
  · show aeval w (X _) = _
    rw [aeval_X]
    rfl
  · exact div_ne_zero (F.aux_sym_9665 a) (F.aux_sym_9665 c)

end aux_sym_5167.aux_sym_6953.AuxNs5683
